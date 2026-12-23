import StackProofs.Top.Glue.TcpRetry
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.PayloadMax4
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import IpLayer.Top.NotOwnAnswer6

/-! # The bare IP Link decision

A bare link needs no address resolution. The fused TCP prepare checks
the destination family and uses IP's size decision. The joined prepare
also checks the next hop and the Link MTU. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (networkTakes ifacePrepare ipLayer ipTakes ipLearns linkTakes linkTold)
open StackEffect.Tx (linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- A bare IP Link cannot wait for a next hop. -/
theorem bare_link_ne_later (s : Stack R MB) (frame : Frame U32) (link : _)
    (medium : s.link.medium = .Ip) :
    linkTakes.LayerInst.header s.link frame ≠ ok (.Later, link) := by
  intro waiting
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link frame = _ at waiting
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at waiting
  obtain ⟨⟨answer, _⟩, prepared, returned⟩ := Library.bind_ok_inv waiting
  cases answer with
  | Now _ | Never _ => simp at returned
  | Later =>
    unfold Link.prepare_header at prepared
    obtain ⟨decision, decided, completed⟩ := Library.bind_ok_inv prepared
    cases decision with
    | Never _ => simp at completed
    | Now hd =>
      rcases hd with ⟨len, ⟨mac, slot⟩, least⟩
      change (if (slot != core.num.Usize.MAX) = true then _ else _) = _ at completed
      split at completed
      · obtain ⟨_, _, done⟩ := Library.bind_ok_inv completed
        simp at done
      · simp at completed
    | Later =>
      have header : LinkEffect.headerAnswer linkMem s.link frame = ok .Later := by
        simp only [LinkEffect.headerAnswer, decided, bind_ok]
      cases (LinkEffect.header_effect linkMem s.link frame .Later).mp header with
      | v4 _ eth _ _ | v6 _ _ eth _ _ => rw [medium] at eth; cases eth

private theorem header_to_bytes_le {send : IpSend U32 Unit} {len : Usize}
    {most : U32} {hop : Option addresses.Address} {header : layer.Header (Frame U32)}
    (ready : fictionet_layer_ip.header_to send len most hop = ok (.Now header)) :
    header.requested.bytes.val ≤ len.val + most.val := by
  cases IpEffect.header_to_to_run ready with
  | @now _ headerBytes bytes within length sum =>
    obtain ⟨len32, length', value⟩ := DatagramsEffect.length_val len
    have same := Library.ok_inj (length.symm.trans length')
    have added := UScalar.add_equiv headerBytes send.payload
    rw [sum] at added
    have val : bytes.val = headerBytes.val + send.payload.val := added.2.1
    have payload : send.payload.val ≤ most.val := not_lt.mp within
    rw [same, value] at val
    change bytes.val ≤ len.val + most.val
    omega

private theorem ip_header4_bytes_le (s : Stack R MB) (send : IpSend U32 Unit)
    {src dst : U32} {hop : Option addresses.Address} {header : layer.Header (Frame U32)}
    (run : fictionet_layer_ip.Host.header4 (StackEffect.Tx.ipMem R MB) s.ip.host send src dst hop =
      ok (.Now header)) :
    header.requested.bytes.val ≤ 20 + s.ip.host.payload_max.1.val := by
  have ready := IpEffect.header4_ready (StackEffect.Tx.ipMem R MB) run
  have body := run
  unfold fictionet_layer_ip.Host.header4 at body
  obtain ⟨most, cap, body⟩ := Library.bind_ok_inv body
  obtain ⟨answer, read, body⟩ := Library.bind_ok_inv body
  cases answer with
  | Later | Never _ => simp [bind_ok] at body
  | Now candidate =>
    have comes := IpEffect.header4_now (StackEffect.Tx.ipMem R MB) cap read ready
    have same := layer.Sending.Now.inj (Library.ok_inj (comes.symm.trans run))
    subst candidate
    have bytes := header_to_bytes_le read
    have maximum := IpLayerPmtu.payload_max4_le cap
    have length : fictionet_layer_ip.v4.HEADER.val = 20 := by
      unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
      rfl
    rw [length] at bytes
    omega

/-- IP's ready packet is bounded by the outgoing family's cached payload limit
plus the IP header. Path-specific reductions can only lower that bound. -/
theorem ip_ready_bytes_le (s : Stack R MB) (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (ready : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    header.requested.bytes.val ≤ match request.destination with
      | .V4 _ => 20 + s.ip.host.payload_max.1.val
      | .V6 _ => 40 + s.ip.host.payload_max.2.val := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (StackEffect.Tx.ipMem R MB) s.ip request = _ at ready
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at ready
  obtain ⟨answer, read, returned⟩ := Library.bind_ok_inv ready
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj returned
  cases (IpEffect.header_for_effect (StackEffect.Tx.ipMem R MB) _ _ _).mp read with
  | unspecified destination _ _ _ _ _ route
  | held destination _ _ _ _ _ route =>
    rw [destination]
    cases route with
    | routed _ _ _ _ _ result => exact ip_header4_bytes_le s request result
  | anyIp destination _ _ _ _ _ _ result =>
    rw [destination]
    cases (IpEffect.header_any_ip4_effect (StackEffect.Tx.ipMem R MB) _ _ _ _ _).mp result with
    | routed _ _ _ _ _ result => exact ip_header4_bytes_le s request result
  | v6 destination _ result =>
    rw [destination]
    have bytes := header_to_bytes_le result
    have length : fictionet_layer_ip.v6.HEADER.val = 40 := by
      unfold fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
      rfl
    simpa only [length] using bytes
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect (StackEffect.Tx.ipMem R MB) _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect (StackEffect.Tx.ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now

/-- With the IP payload limit and Link MTU aligned, a supported bare
next hop adds a zero-length header to an IP-ready packet. -/
theorem bare_ip_ready_header (s : Stack R MB) (pending : layer.Pending (Frame U32))
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (medium : s.link.medium = .Ip)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (aligned : (match request.destination with
      | .V4 _ => 20 + s.ip.host.payload_max.1.val
      | .V6 _ => 40 + s.ip.host.payload_max.2.val) ≤ (LinkEffect.sendMtu s.link header.requested.next_hop).val) :
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Now ⟨header.len, (), header.least⟩, ⟨s.link, s.ip, pending⟩) :=
  bare_network_header s pending request header medium ipReady enabled
    (not_lt.mpr (Nat.le_trans (ip_ready_bytes_le s request header ipReady) aligned))

private theorem network_link_refused (s : Stack R MB) (pending : layer.Pending (Frame U32))
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32)) (why reported : SendRefusal)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (linkRefused : LinkEffect.HeaderRun linkMem s.link header.requested (.Never why))
    (limit : header.len.val ≤ U32.max)
    (converted : tx.transport_refusal why header.len = ok reported) :
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Never reported, ⟨s.link, s.ip, pending⟩) := by
  obtain ⟨mac, slot, decision⟩ := LinkEffect.decide_of_header linkMem linkRefused
  have prepared : Link.prepare_header linkMem s.link header.requested = ok (.Never why, s.link) := by
    unfold Link.prepare_header
    rw [LinkEffect.decide_of_run linkMem decision, bind_ok]
    rfl
  obtain ⟨_, called⟩ := LinkEffect.send_to_header linkMem s.link header.requested (.Never why) s.link prepared
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
    ok (.Never why, s.link) at called
  have converts := ip_prepared_refusal_eq s.ip why header.len limit
  rw [converted] at converts
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipReady, bind_ok]
  simp only [called, converts, bind_ok, uncurry_apply_pair]

/-- On either medium, if the destination and next hop are disabled on the
link, the fused check and joined refusal report the same local-network error. -/
theorem prepare_tcp_link_disabled_eq (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (destination : LinkEffect.v6DisabledHop s.link offer.requested.destination)
    (nextHop : LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (headerBound : header.len.val ≤ U32.max)
    (unsent : (tcpLayer tcp).unsent offered s.last_now .LocalNetwork = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have noFamily := LinkEffect.unsupported_family linkMem s.link offer.requested.destination destination
  have fast : tx.Stack.tx_ip_header { s with turn := .First } offer.requested = ok (.Never .LocalNetwork) := by
    exact tx_ip_header_from_ready s offer.requested header false noFamily ipReady
  have joined := network_link_refused s nextInner offer.requested header .LocalNetwork .LocalNetwork
    ipReady (.disabledV6 nextHop) headerBound rfl
  have prepared := iface_prepare_tcp_refused tcp udp s t offered next u uIdle holder inner outer offer
    .LocalNetwork _ _ _ lowerOffer tcpReady udpIdle quiet joined unsent lower
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t s.last_now = _ at tcpReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    tcp offered s.last_now .LocalNetwork = _ at unsent
  exact ⟨(StackEffect.Tx.PrepareTcpIp.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fast) unsent).run,
    (StackEffect.Tx.PrepareTcpEth.never tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fast) unsent).run,
    prepared⟩

/-- If IP admits a packet larger than the Link MTU, the bare IP fast path
returns an emit plan while the joined header refuses it. A comparison
of reachable sends must establish agreement between the two limits. -/
theorem prepare_tcp_bare_over_link_mtu (s : Stack R MB)
    (t offered : fictionet_layer_tcp.Tcp T B G C O) (pending : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (total : Usize) (reported : SendRefusal)
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (over : header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (size : header.len + offer.len = ok total)
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal (.TooLarge (LinkEffect.sendMtu s.link header.requested.next_hop))
      header.len = ok reported) :
    tx.Stack.prepare_tcp_ip tcp s t =
      ok (.Emit ⟨header.len, total, offer.requested⟩, { s with turn := .First }, offered) ∧
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ offer.requested =
      ok (.Never reported, ⟨s.link, s.ip, pending⟩) := by
  refine ⟨?_, network_link_refused s pending offer.requested header _ reported
    ipReady (.tooLarge enabled over) headerBound refusal⟩
  have fast := tx_ip_header_now s offer.requested header carried ipReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t s.last_now = _ at tcpReady
  exact (StackEffect.Tx.PrepareTcpIp.emit tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fast) size).run

#print axioms bare_link_ne_later
#print axioms bare_ip_ready_header
#print axioms prepare_tcp_link_disabled_eq
#print axioms prepare_tcp_bare_over_link_mtu

end StackGlue
