import IpLayer.Top.HeaderReady
import StackProofs.Top.Glue.LowerAt
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.TcpBareRetry
import LinkLayer.Top.SendToWraps

/-! # What IP and Link do with a transport's unit

IP has a header for the request, or has none now, or never. With the header it writes the packet,
which is at most the interface's MTU. On Ethernet Link then has the address of the next hop, or
asks for it, or refuses. Every one of these calls returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- IP's answer for the unit `rq`. A packet it can carry fits the interface's MTU, and is written. -/
structure IpCarries (m : PublicModel p) (s : stackOn! p.link p.ip)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (answer : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  decides : fictionet_layer_ip.Host.header_for (ipMem p.ip) s.ip.host rq = ok answer
  header : (ipTakes p.ip).LayerInst.header s.ip rq = ok (answer, s.ip)
  short : ∀ hd, answer = .Now hd → hd.len.val ≤ 40 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    hd.requested.bytes.val ≤ m.base.mtu.val
  wraps : ∀ hd, answer = .Now hd → ∀ out : Slice U8, out.length = hd.len.val + rq.payload.val →
    ∃ ip out', (ipTakes p.ip).LayerInst.wrap s.ip s.last_now rq out = ok (ip, out') ∧ out'.length = out.length
  wants : ∃ ip, (ipTakes p.ip).LayerInst.want s.ip s.last_now rq = ok ip

theorem LowerAt.ip_carries {s : stackOn! p.link p.ip} (at_ : LowerAt m s)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : ∃ answer, IpCarries m s rq answer := by
  have spec := ipNativeUnifiedRel_admittedClockSpec (im := p.ip) m.base.ipCfg [] [] [] publicInitialSix
    m.base.ipStart m.base.mtu m.base.ipMtu
  obtain ⟨answer, decides⟩ := ipNativeUnifiedRel_header_totality rq at_.ip
  have header := IpLayerTop.header_ready.mpr ⟨decides, rfl⟩
  obtain ⟨same, prepared, again, _, _, now_, _⟩ := spec.header rq at_.ip
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans header)
  obtain ⟨ip, _, want, _⟩ := spec.want s.last_now rq at_.ip
  have shape := fun hd (is : same = .Now hd) =>
    IpLayerPads.header_shape (ipMem p.ip) s.ip rq hd (is ▸ decides)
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
inductive LinkCarries (now : U64) (link : p.link.State) (rq : fictionet_interface_packets.Frame U32) :
    fictionet_layer_link.SendTo → p.link.State → Prop
  | now {mac next} (sends : fictionet_layer_link.Link.send_to p.link.mem link rq = ok (.Now mac, next))
      (wraps : ∀ out : Slice U8, out.length = 14 + rq.bytes.val →
        ∃ last out', fictionet_layer_link.Link.wrap_resolved p.link.mem next now rq mac out = ok (last, out') ∧
          out'.length = out.length) : LinkCarries now link rq (.Now mac) next
  | later {next} (sends : fictionet_layer_link.Link.send_to p.link.mem link rq = ok (.Later, next))
      (wants : ∃ asked, p.link.takes.LayerInst.want next now rq = ok asked) : LinkCarries now link rq .Later next
  | never {why next} (sends : fictionet_layer_link.Link.send_to p.link.mem link rq = ok (.Never why, next)) :
      LinkCarries now link rq (.Never why) next

/-- To the address that `send_to` answered, `wrap_resolved` is the layer's `wrap`. -/
private theorem LowerAt.wrap_resolved_eq {s : stackOn! p.link p.ip} (at_ : LowerAt m s) (medium : s.link.medium = .Ethernet)
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {next : p.link.State}
    (sent : fictionet_layer_link.Link.send_to p.link.mem s.link rq = ok (.Now mac, next)) (now : U64) (out : Slice U8) :
    fictionet_layer_link.Link.wrap_resolved p.link.mem next now rq mac out = p.link.layer.wrap next now rq out := by
  have link := at_.link
  rw [m.base.linkRel] at link
  rw [(configuredLinkRelForMedium_media link).1] at medium
  rw [medium, configuredLinkLogRelForMedium] at link
  split at link
  · exact link.1.wrap_resolved_eq sent now out
  · exact link.1.wrap_resolved_eq sent now out

theorem LowerAt.link_carries {s : stackOn! p.link p.ip} (at_ : LowerAt m s) (medium : s.link.medium = .Ethernet)
    (now : U64) (rq : fictionet_interface_packets.Frame U32) :
    ∃ answer next, LinkCarries now s.link rq answer next := by
  obtain ⟨answer, next, header, live, _, now_, _⟩ := m.base.link.m₁.header rq at_.link
  have sent := LinkLayerTop.send_to_of_header header
  cases answer with
  | Never why => exact ⟨_, _, .never sent⟩
  | Later =>
    obtain ⟨asked, _, wants, _⟩ := m.base.link.m₁.want now rq live
    exact ⟨_, _, .later sent ⟨asked, wants⟩⟩
  | Now hd =>
    obtain ⟨mac, sends⟩ := sent
    obtain rfl := LinkLayerTop.header_ethernet medium header
    obtain ⟨_, _, wraps, _⟩ := now_ _ rfl
    have fourteen : fictionet_layer_link.HEADER.val = 14 := by simp [fictionet_layer_link.HEADER]
    refine ⟨_, _, .now sends fun out length => ?_⟩
    obtain ⟨last, out', _, wrap, length', _⟩ := wraps now out (by change fictionet_layer_link.HEADER.val ≤ _; omega)
      (by change out.length - fictionet_layer_link.HEADER.val = _; omega)
    exact ⟨last, out', (at_.wrap_resolved_eq medium sends now out).trans wrap, length'⟩

#print axioms LowerAt.ip_carries
#print axioms LowerAt.link_carries

end StackGlue.Poll
