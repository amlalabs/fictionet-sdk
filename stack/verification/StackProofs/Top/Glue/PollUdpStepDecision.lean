import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! Classify the native UDP step by the actual UDP, IP and Link
prepare results, before matching its ordered calls against the join. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core fictionet_layer_link
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- IP header decisions use the native input IP state. -/
theorem udp_ip_header_keeps_state
    {s next : StackDriven.IpState R MB} {request : IpSend U32 Unit}
    {answer : layer.Sending (Frame U32) SendRefusal}
    (header : (ipLayer R MB).header s request = ok (answer, next)) : next = s := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s request = _ at header
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv header
  exact (Library.ok_pair_inj returned).2.symm

/-- Waiting and refused Link headers leave the Link state in place. -/
theorem link_prepare_nonready_keeps_link {before after : StackDriven.LinkState}
    {request : Frame U32}
    {answer : layer.Sending (Std.Array U8 6#usize) SendRefusal}
    (quiet : ∀ h, answer ≠ .Now h)
    (returned : Link.prepare_header linkMem before request = ok (answer, after)) :
    after = before := by
  unfold Link.prepare_header at returned
  obtain ⟨decision, _, returned⟩ := Library.bind_ok_inv returned
  cases decision with
  | Later | Never _ =>
    exact (Library.ok_pair_inj returned).2.symm
  | Now header =>
    rcases header with ⟨len, ⟨mac, slot⟩, least⟩
    change (if (slot != core.num.Usize.MAX) = true then _ else _) = _ at returned
    split at returned
    · obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      exact (quiet _ (Library.ok_pair_inj returned).1.symm).elim
    · exact (quiet _ (Library.ok_pair_inj returned).1.symm).elim

/-- A ready Ethernet Link decision always uses the native header length
and minimum frame size. -/
theorem udp_ethernet_link_offer_size {link next : StackDriven.LinkState} {req : Frame U32}
    {header : layer.Header (Std.Array U8 6#usize)}
    (medium : link.medium = .Ethernet)
    (read : Link.prepare_header linkMem link req = ok (.Now header, next)) :
    header = ⟨HEADER, header.requested, MIN_FRAME⟩ := by
  rcases header with ⟨len, mac, least⟩
  have linkHeader := (LinkEffect.send_to_header_now linkMem link next req len least mac read).2
  have answer := LinkEffect.header_answer_of_ok linkMem link next req _ linkHeader
  cases (LinkEffect.header_effect linkMem link req _).mp answer with
  | bare _ _ bare =>
    rw [medium] at bare
    cases bare
  | v4 _ _ _ run => cases run; rfl
  | v6 _ _ _ _ run => cases run; rfl

/-- The IP decision is common to both media. A ready offer uses the
bare-IP family check or the Ethernet next-hop decision. -/
inductive UdpOfferDecision (s : Stack R MB) (offer : layer.Header (IpSend U32 Unit)) : Bool → Prop
  | ipWait {isIp : Bool}
      (header : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip)) :
      UdpOfferDecision s offer isIp
  | ipRefused {isIp : Bool} {why : SendRefusal}
      (header : (ipLayer R MB).header s.ip offer.requested = ok (.Never why, s.ip)) :
      UdpOfferDecision s offer isIp
  | bareReady {header : layer.Header (Frame U32)}
      (ip : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
      (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true) :
      UdpOfferDecision s offer true
  | bareDisabled {header : layer.Header (Frame U32)}
      (ip : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
      (destination : LinkEffect.v6DisabledHop s.link offer.requested.destination)
      (hop : LinkEffect.v6DisabledHop s.link header.requested.next_hop) :
      UdpOfferDecision s offer true
  | ethernetReady {header : layer.Header (Frame U32)} {link : StackDriven.LinkState}
      {linkOffer : layer.Header (Std.Array U8 6#usize)}
      (ip : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
      (route : Link.prepare_header linkMem s.link header.requested = ok (.Now linkOffer, link)) :
      UdpOfferDecision s offer false
  | ethernetWait {header : layer.Header (Frame U32)} {link : StackDriven.LinkState}
      (ip : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
      (route : Link.prepare_header linkMem s.link header.requested = ok (.Later, link)) :
      UdpOfferDecision s offer false
  | ethernetRefused {header : layer.Header (Frame U32)} {link : StackDriven.LinkState}
      {why : SendRefusal}
      (ip : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
      (route : Link.prepare_header linkMem s.link header.requested = ok (.Never why, link)) :
      UdpOfferDecision s offer false

theorem udp_offer_decision {s : Stack R MB} {offer : layer.Header (IpSend U32 Unit)} {isIp : Bool}
    {answer : layer.Sending (Frame U32) SendRefusal} {ip : StackDriven.IpState R MB}
    (ipHeader : (ipLayer R MB).header s.ip offer.requested = ok (answer, ip))
    (linkHeader : isIp = false → ∀ req, ∃ route link,
      Link.prepare_header linkMem s.link req = ok (route, link)) :
    UdpOfferDecision s offer isIp := by
  have same := udp_ip_header_keeps_state ipHeader
  subst ip
  cases answer with
  | Later => exact .ipWait ipHeader
  | Never _ => exact .ipRefused ipHeader
  | Now header =>
    cases isIp with
    | true =>
      by_cases disabled : LinkEffect.v6DisabledHop s.link offer.requested.destination
      · exact .bareDisabled ipHeader disabled (ip_ready_next_hop_disabled disabled ipHeader)
      · exact .bareReady ipHeader (LinkEffect.supported_family linkMem _ _ disabled)
    | false =>
      obtain ⟨route, link, read⟩ := linkHeader rfl header.requested
      cases route with
      | Now _ => exact .ethernetReady ipHeader read
      | Later => exact .ethernetWait ipHeader read
      | Never _ => exact .ethernetRefused ipHeader read

/-- Invert the native step at the actual UDP offer. The empty case
preserves the prepare's UDP writeback even when no offer was selected. -/
theorem udp_step_decision {isIp : Bool} {ready after : State} {went : iface.Went}
    (udpRead : ∃ offer next,
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
        ok (offer, next))
    (ipRead : ∀ req, ∃ answer ip, (ipLayer R MB).header ready.ifaceState.stack.ip req = ok (answer, ip))
    (linkRead : isIp = false → ∀ req, ∃ route link,
      Link.prepare_header linkMem ready.ifaceState.stack.link req = ok (route, link))
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState
      now ready.dev ready.sockets = ok (went, after.toTuple)) :
    (went = .Nothing ∧ ∃ next,
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now = ok (none, next) ∧
      after = { ready with sockets := { ready.sockets with udp := { ready.sockets.udp with udp := next } } }) ∨
    (went ≠ .Nothing ∧ ∃ offer next,
      (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now = ok (some offer, next) ∧
      UdpOfferDecision ready.ifaceState.stack offer isIp) := by
  obtain ⟨offer, next, prepared⟩ := udpRead
  cases offer with
  | none =>
    have expected := udp_step_nothing_eq driver tcp udp isIp ready.ifaceState ready.sockets
      now ready.dev next prepared
    have equal := Library.ok_inj (returned.symm.trans expected)
    obtain ⟨empty, stateEq⟩ := Prod.mk.inj equal
    left
    refine ⟨empty, next, prepared, ?_⟩
    cases after
    cases ready
    simp only [EgressState.toTuple, Prod.mk.injEq] at stateEq
    obtain ⟨rfl, rfl, rfl⟩ := stateEq
    rfl
  | some offer =>
    have active (h : went = .Nothing) : False := by
      obtain ⟨_, _, _, idle, _⟩ := udp_step_nothing_inv (by simpa only [h, EgressState.toTuple] using returned)
      cases (Library.ok_pair_inj (prepared.symm.trans idle)).1
    obtain ⟨answer, ip, header⟩ := ipRead offer.requested
    exact .inr ⟨active, offer, next, prepared, udp_offer_decision header linkRead⟩

#print axioms udp_ip_header_keeps_state
#print axioms link_prepare_nonready_keeps_link
#print axioms udp_ethernet_link_offer_size
#print axioms udp_offer_decision
#print axioms udp_step_decision

end StackGlue.Poll
