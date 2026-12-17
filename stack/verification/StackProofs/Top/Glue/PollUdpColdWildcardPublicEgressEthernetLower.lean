import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerIpClock
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerLink
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerStation
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare

/-! # The lower state one sent Ethernet UDP step returns

From the receipt of the sent step: Link's relation on the returned Link state
with the SEND and the frame added to its history, the interface's own address
as the frame's source, the deadline written back, and the IP clock and IPv6
route cache the next send starts from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams
open Machines Machines.Calls
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The lower state `final` after the sent step `v` from `start`. -/
structure EthernetUdpLowerReturn {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) (start final : Stack R MB)
    (v : EthernetUdpValues D UM U P Rows Addr)
    (linkLog : List E) (linkHistory : List PollLinkEv) (linkEvents : List E) : Prop where
  /-- Link took the IP packet and handed down the frame. The frame is the first
  `frame_len` octets of the buffer, however long the buffer is. -/
  link : pack.Rel₁ final.link (linkLog ++ linkEvents)
    (linkHistory ++ [.above (.unit v.header.requested v.slices.ipWire.val),
      .down (.unit () (v.frame.val.take v.plan.frame_len.val))])
  linkAt : pack.r₁.At (pack.r₁.clock linkLog start.last_now) linkEvents
  linkOnTime : OnTime pack.r₁ linkLog linkEvents
    (pack.r₁.clock linkLog start.last_now) (pack.r₁.clock linkLog start.last_now)
  medium : final.link.medium = .Ethernet
  coherent : LinkLayerArp.LinkCoherent final.link
  address : final.link.address = start.link.address
  /-- The literal deadline writeback, and the value it leaves. -/
  settled : Stack.sync_link_due { start with link := final.link, ip := final.ip, turn := .First } = ok final
  linkDue : final.link_due.val = min final.link.due.val final.link.arp_due.val
  lastNow : final.last_now = start.last_now
  clock : final.ip.host.now.val = callTime final.last_now
  routes : liveRoutes6 final.ip = liveRoutes6 start.ip
  fresh : Last6Fresh (liveRoutes6 final.ip) final.ip

/-- The frame's source address, for either next hop, is the interface's own
address before the step. -/
theorem EthernetUdpSent.frame_octets_start_address {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetUdpValues D UM U P Rows Addr}
    (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
    (medium : s.stack.link.medium = .Ethernet) :
    v.frame.val = v.mac.val ++ s.stack.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind v.header.requested.next_hop)).val ++
      v.slices.ipWire.val ++
      List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8 ++
      v.buf.val.drop v.plan.frame_len.val := by
  have planned := link_send_to_only_neighbour_hint sent.sendTo
  have kept := link_wrap_resolved_keeps_station sent.written.link
  have address : s'.stack.link.address = s.stack.link.address := by
    rw [kept.2.2]
    change v.link.address = _
    rw [planned]
  rw [← address]
  exact (sent.frame_octets medium).2.1

/-- IP never gives an IPv6 destination a header from an IPv4 source. -/
private theorem header_now_source_v6 {host : _} {rq : IpSend U32 Unit} {b : Std.Array U8 16#usize}
    {header : layer.Header (fictionet_interface_packets.Frame U32)}
    (destination : rq.destination = .V6 b)
    (ready : fictionet_layer_ip.Host.header_for (ipMem R MB) host rq = ok (.Now header)) :
    ∃ a, rq.source = .V6 a := by
  cases source : rq.source with
  | V6 a => exact ⟨a, rfl⟩
  | V4 a =>
    have refused : fictionet_layer_ip.Host.hop6_for (ipMem R MB) host rq (core.num.U128.from_be_bytes b) =
        ok (.Err (.Never .Arguments)) := by
      unfold fictionet_layer_ip.Host.hop6_for fictionet_layer_ip.Host.route6_for
      simp only [source, bind_ok]
    cases (IpEffect.header_for_effect (ipMem R MB) host rq _).mp ready with
    | v6 aim found _ =>
      rw [destination] at aim
      cases aim
      cases Library.ok_inj (refused.symm.trans found)
    | v6Refused aim found =>
      rw [destination] at aim
      cases aim
      cases Library.ok_inj (refused.symm.trans found)
    | unspecified aim | held aim | anyIp aim => rw [destination] at aim; cases aim

/-- Any sent Ethernet UDP packet whose IP request names its own length. -/
theorem EthernetUdpSent.lower_return {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetUdpValues D UM U P Rows Addr}
    (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
    (payload : v.unit.requested.payload.val = v.unit.len.val)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ s.stack.link linkLog linkHistory)
    (medium : s.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent s.stack.link)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (ahead : ∀ a, v.unit.requested.destination = .V4 a → liveRoutes6 s.stack.ip ≠ [] →
      s.stack.ip.host.last6.2.2 ≠ none →
      callTime s.stack.last_now < s.stack.ip.host.last6_until.val) :
    ∃ linkEvents, EthernetUdpLowerReturn pack s.stack s'.stack v linkLog linkHistory linkEvents := by
  have w := sent.written
  have planned := link_send_to_only_neighbour_hint sent.sendTo
  obtain ⟨keptMedium, _, keptAddress⟩ := link_wrap_resolved_keeps_station w.link
  have request : v.plan.ip_request = v.unit.requested := by rw [sent.plan]
  have linkRequest : v.plan.link_request = v.header.requested := by rw [sent.plan]
  have macEq : v.plan.mac = v.mac := by rw [sent.plan]
  have wrapLink := w.link
  rw [linkRequest, macEq] at wrapLink
  have wrapIp := w.ip
  rw [request] at wrapIp
  have head := sent.headerRange
  have range := sent.payloadRange
  have least := sent.minimum
  have framedLength : v.slices.framed.length = v.plan.total.val := by
    rw [← link_wrap_resolved_length wrapLink, w.linkLength]
  have behind : v.slices.framed.val.drop 14 = v.slices.ipWire.val := by
    have sizes := congrArg List.length w.framed
    have whole : v.slices.framed.val.length = v.plan.total.val := framedLength
    have inner : v.slices.ipWire.val.length = v.plan.total.val - 14 := w.ipLength.trans w.packetLength
    rw [List.length_append] at sizes
    rw [w.framed]
    exact List.drop_left' (by omega)
  obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s.stack.ip v.unit.requested v.header sent.ipHeader
  obtain ⟨events, live, timed, ordered, cohered⟩ := pack.send_to_wrap_resolved link medium coherent
    sent.sendTo (by omega) (by omega) wrapLink
  have wireLength : v.slices.linkWire.val.length = v.plan.total.val := w.linkLength
  have frame : pad 60 v.slices.linkWire.val = v.frame.val.take v.plan.frame_len.val := by
    rw [w.out, List.take_left' (by
      rw [List.length_append, List.length_replicate, wireLength]; omega)]
    unfold pad
    rw [wireLength]
    congr 2
    omega
  rw [behind, frame] at live
  have dueAfter : s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val := by
    have written := congrArg (fun st : Stack R MB => st.link_due) w.stack
    change s'.stack.link_due = linkDueAfter v.plan.link_request.next_hop s.stack.link_due s'.stack.link at written
    rw [written, linkRequest]
    cases hop : v.header.requested.next_hop with
    | V4 a =>
      obtain ⟨same, sameArp⟩ := wrap_resolved_v4_keeps_due hop wrapLink
      obtain ⟨first, firstArp⟩ := send_to_keeps_due sent.sendTo
      change s.stack.link_due.val = _
      rw [same, sameArp, due]
      change _ = min v.link.due.val v.link.arp_due.val
      rw [first, firstArp]
    | V6 a =>
      unfold linkDueAfter
      dsimp only
      split
      · rename_i lt; exact (min_eq_left (Nat.le_of_lt lt)).symm
      · rename_i ge; exact (min_eq_right (Nat.le_of_not_lt ge)).symm
  have wholeStack : s'.stack = { s.stack with
      link := s'.stack.link, ip := s'.stack.ip, turn := .First, link_due := s'.stack.link_due } := by
    have dueEq : s'.stack.link_due = linkDueAfter v.plan.link_request.next_hop s.stack.link_due s'.stack.link :=
      congrArg (fun st : Stack R MB => st.link_due) w.stack
    rw [dueEq]
    exact w.stack
  have lastNow : s'.stack.last_now = s.stack.last_now := by
    rw [wholeStack]
  obtain ⟨clock, routes, fresh⟩ := ip_wrap_last6Fresh_of_admitted admitted (fun notSix => by
    cases destination : v.unit.requested.destination with
    | V4 a => exact ahead a destination
    | V6 b =>
      obtain ⟨a, source⟩ := header_now_source_v6 destination sent.ipHeader
      exact absurd destination (notSix a b source)) wrapIp
  exact ⟨events, {
    link := live, linkAt := timed, linkOnTime := ordered
    medium := by rw [keptMedium]; change v.link.medium = _; rw [planned]; exact medium
    coherent := cohered
    address := by rw [keptAddress]; change v.link.address = _; rw [planned]
    settled := by
      rw [StackEffect.sync_link_due_eq]
      conv_rhs => rw [wholeStack]
      dsimp only
      split
      · rename_i lt
        have : s'.stack.link_due = s'.stack.link.due :=
          UScalar.eq_of_val_eq (dueAfter.trans (min_eq_left (Nat.le_of_lt lt)))
        rw [this]
      · rename_i ge
        have : s'.stack.link_due = s'.stack.link.arp_due :=
          UScalar.eq_of_val_eq (dueAfter.trans (min_eq_right (Nat.le_of_not_lt ge)))
        rw [this]
    linkDue := dueAfter
    lastNow
    clock := by rw [lastNow]; exact clock
    routes, fresh }⟩

/-- The same for a tracked wildcard, from a reached poll clock. The returned
stack is at a reached poll clock again. -/
theorem coldWildcard_ethernet_sent_lower_return {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetUdpValues D UM U P Rows Addr} {n : Usize} {occ : ColdWildcardOccurrence}
    {s1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
    (made : ColdWildcardPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp s1 v.prepared
      s.stack.last_now occ v.unit)
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ s.stack.link linkLog linkHistory)
    (medium : s.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent s.stack.link)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (cache : IpLast6FreshAtPollClock s.stack) :
    (∃ linkEvents, EthernetUdpLowerReturn pack s.stack s'.stack v linkLog linkHistory linkEvents) ∧
      IpLast6FreshAtPollClock s'.stack := by
  have small := made.small
  have asked := congrArg (fun hd : layer.Header (IpSend U32 Unit) => hd.requested.payload.val) made.request
  change _ = (UScalar.cast .U32 v.unit.len).val at asked
  have payload : v.unit.requested.payload.val = v.unit.len.val := by
    have len := made.len
    rw [asked, UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    unfold _root_.Udp.maxLength at small
    change v.unit.len.val < 2 ^ 32
    omega
  obtain ⟨_, ahead⟩ := cache.fresh_and_ahead
  obtain ⟨events, lower⟩ := sent.lower_return payload pack link medium coherent due admitted (fun _ _ => ahead)
  exact ⟨⟨events, lower⟩, ipLast6FreshAtPollClock_of_returned lower.clock lower.fresh⟩

#print axioms EthernetUdpSent.frame_octets_start_address
#print axioms EthernetUdpSent.lower_return
#print axioms coldWildcard_ethernet_sent_lower_return

end StackGlue.Poll
