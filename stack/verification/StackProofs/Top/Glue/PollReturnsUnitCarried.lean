import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerLink
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.TcpBareRetry
import LinkLayer.Effect.Discovery.Resolving

/-! # What IP and Link do with a transport's unit

IP has a header for the request, or has none now, or never. With the header it writes the packet,
which is at most the interface's MTU. On Ethernet Link then has the address of the next hop, or
asks for it, or refuses. Every one of these calls returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes ipTakes ipLayer)
open StackEffect.Tx (linkMem ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- Link and IP at their histories, ready for a transport's turn. -/
structure LowerAt (m : PublicModel p) (s : Stack p.R p.MB) : Prop where
  link : m.base.link.Rel₁ s.link m.linkLog m.linkEvents
  ip : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip m.ipLog m.ipEvents
  clock : s.ip.host.now.val ≤ callTime s.last_now
  fresh : Last6Fresh (liveRoutes6 s.ip) s.ip

theorem PublicTurnReady.lowerAt {before : p.State} (ready : PublicTurnReady p before m) :
    LowerAt m (unlimitedStack before.ifaceState.stack) :=
  ⟨ready.2.link, ready.2.ip, ready.2.clock, fun routes some_ => (ready.1.2 routes).resolve_left some_⟩

theorem LowerAt.medium {s : Stack p.R p.MB} (at_ : LowerAt m s) : s.link.medium = m.base.medium := by
  have link := at_.link
  rw [m.base.linkRel] at link
  exact (configuredLinkRelForMedium_media link).1

/-- IP's answer for the unit `rq`. A packet it can carry fits the interface's MTU, and is written. -/
structure IpCarries (m : PublicModel p) (s : Stack p.R p.MB)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (answer : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  decides : fictionet_layer_ip.Host.header_for (ipMem p.R p.MB) s.ip.host rq = ok answer
  header : (ipTakes p.R p.MB).LayerInst.header s.ip rq = ok (answer, s.ip)
  short : ∀ hd, answer = .Now hd → hd.len.val ≤ 40 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    hd.requested.bytes.val ≤ m.base.mtu.val
  wraps : ∀ hd, answer = .Now hd → ∀ out : Slice U8, out.length = hd.len.val + rq.payload.val →
    ∃ ip out', (ipTakes p.R p.MB).LayerInst.wrap s.ip s.last_now rq out = ok (ip, out') ∧ out'.length = out.length
  wants : ∃ ip, (ipTakes p.R p.MB).LayerInst.want s.ip s.last_now rq = ok ip

theorem LowerAt.ip_carries {s : Stack p.R p.MB} (at_ : LowerAt m s)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) : ∃ answer, IpCarries m s rq answer := by
  have spec := ipNativeUnifiedRel_admittedClockSpec (R := p.R) (MB := p.MB) m.base.ipCfg [] [] [] publicInitialSix
    m.base.ipStart m.base.mtu m.base.ipMtu
  obtain ⟨answer, decides⟩ := ipNativeUnifiedRel_header_totality rq at_.ip
  have header := layer_header_of_host decides
  obtain ⟨same, prepared, again, _, _, now_, _⟩ := spec.header rq at_.ip at_.fresh
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans header)
  obtain ⟨ip, _, want, _⟩ := spec.want s.last_now rq at_.ip
  have shape := fun hd (is : same = .Now hd) =>
    IpLayerPads.header_shape (ipMem p.R p.MB) s.ip rq hd (is ▸ decides)
  refine ⟨same, decides, header, fun hd is => ?_, fun hd is out length => ?_, ⟨ip, want⟩⟩
  · obtain ⟨short, _, bytes⟩ := shape hd is
    refine ⟨short, bytes, ?_⟩
    have fits := at_.ip.egressMtu
    have most := ip_ready_bytes_le s rq hd (is ▸ header)
    have mtu : s.ip.host.config.mtu.val = m.base.mtu.val := by rw [fits.device, m.base.ipMtu]
    refine most.trans ?_
    rw [← mtu]
    cases rq.destination with
    | V4 _ => exact fits.payload.1
    | V6 _ => exact fits.payload.2
  · obtain ⟨_, _, wraps, _⟩ := now_ hd is
    obtain ⟨ip', out', _, wrap, length', _⟩ := wraps s.last_now at_.clock out (by omega) (by omega)
    exact ⟨ip', out', wrap, length'⟩

/-- Link's answer on Ethernet for IP's packet `rq`. -/
inductive LinkCarries (now : U64) (link : StackDriven.LinkState) (rq : fictionet_interface_packets.Frame U32) :
    fictionet_layer_link.SendTo → StackDriven.LinkState → Prop
  | now {mac next} (sends : fictionet_layer_link.Link.send_to linkMem link rq = ok (.Now mac, next))
      (wraps : ∀ out : Slice U8, out.length = 14 + rq.bytes.val →
        ∃ last out', fictionet_layer_link.Link.wrap_resolved linkMem next now rq mac out = ok (last, out') ∧
          out'.length = out.length) : LinkCarries now link rq (.Now mac) next
  | later {next asked token} (sends : fictionet_layer_link.Link.send_to linkMem link rq = ok (.Later, next))
      (wants : linkTakes.LayerInst.want next now rq = ok asked)
      (resolving : linkTakes.LayerInst.resolving_v6 asked rq = ok (token, asked))
      (named : ∀ hop, token = some hop → hop ≠ 0#u64 ∧ ∃ a, rq.next_hop = .V6 a) : LinkCarries now link rq .Later next
  | never {why next} (sends : fictionet_layer_link.Link.send_to linkMem link rq = ok (.Never why, next)) :
      LinkCarries now link rq (.Never why) next

/-- Link's layer `wrap` is `wrap_resolved` when the state still resolves the request to that address. -/
private theorem wrap_is_resolved (link : StackDriven.LinkState) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize) (out : Slice U8)
    (medium : link.medium = .Ethernet)
    (chosen : fictionet_layer_link.Link.destination_for_send linkMem link rq.next_hop = ok (some mac, link)) :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap linkMem link now rq out =
      fictionet_layer_link.Link.wrap_resolved linkMem link now rq mac out := by
  have same : { link with medium := .Ethernet } = link := by rw [← medium]
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same, chosen]

theorem LowerAt.link_carries {s : Stack p.R p.MB} (at_ : LowerAt m s) (medium : s.link.medium = .Ethernet)
    (now : U64) (rq : fictionet_interface_packets.Frame U32) :
    ∃ answer next, LinkCarries now s.link rq answer next := by
  have coherent : LinkLayerArp.LinkCoherent s.link := by
    have link := at_.link
    rw [m.base.linkRel] at link
    exact (configuredLinkRelForMedium_media link).2 medium
  obtain ⟨answer, next, header, live, _, now_, _⟩ := m.base.link.m₁.header rq at_.link
  have ran : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link rq =
    ok (answer, next) := header
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at ran
  obtain ⟨⟨sending, next'⟩, prepares, _⟩ := Library.bind_ok_inv ran
  obtain ⟨sends, again⟩ := LinkEffect.send_to_header linkMem s.link rq sending next' prepares
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans header)
  cases sending with
  | Never why => exact ⟨_, _, .never sends⟩
  | Later =>
    obtain ⟨asked, _, wants, after, _⟩ := m.base.link.m₁.want now rq live
    obtain ⟨token, resolving, _⟩ := m.base.link.resolving rq after
    refine ⟨_, _, .later sends wants resolving fun hop is => ?_⟩
    obtain ⟨found, read, exact_⟩ := LinkEffect.resolving_v6_read asked rq
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (read.symm.trans resolving)
    obtain ⟨a, _, _, six, _, _, _, _, _, _, _, nonzero⟩ := exact_ hop is
    exact ⟨nonzero, a, six⟩
  | Now hd =>
    obtain ⟨len, mac, least⟩ := hd
    have ready := LinkLayerArp.ethernet_send_to_prepared medium sends
    obtain ⟨_, chosen, ether⟩ := LinkLayerArp.ethernet_header_destination coherent medium ready
    have same := (LinkEffect.send_to_header_now linkMem s.link next' rq _ _ mac ready).2
    obtain ⟨answered, _⟩ := Library.ok_pair_inj (same.symm.trans again)
    obtain ⟨_, _, wraps, _⟩ := now_ _ answered.symm
    have fourteen : fictionet_layer_link.HEADER.val = 14 := by simp [fictionet_layer_link.HEADER]
    refine ⟨_, _, .now sends fun out length => ?_⟩
    obtain ⟨last, out', _, wrap, length', _⟩ := wraps now out (by change fictionet_layer_link.HEADER.val ≤ _; omega)
      (by change out.length - fictionet_layer_link.HEADER.val = _; omega)
    refine ⟨last, out', ?_, length'⟩
    rw [← wrap_is_resolved next' now rq mac out ether chosen]
    exact wrap

#print axioms LowerAt.ip_carries
#print axioms LowerAt.link_carries

end StackGlue.Poll
