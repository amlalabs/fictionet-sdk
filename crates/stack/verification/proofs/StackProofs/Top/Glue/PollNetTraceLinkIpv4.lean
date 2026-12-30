import IpLayer.Top.Join.V6UpFromBelow
import LinkLayer.Top.Form.BareIpFlag
import LinkLayer.Top.Ipv4Up
import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollNetTraceReached

/-! # An IPv4 packet that IP took from the link is of a frame that came -/

open Aeneas Aeneas.Std Result fictionet_stack
open LinkLayerForm Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

private theorem PublicReached.link_rel (reached : PublicReached p state m) : ∃ link, m.base.link.Rel₁ link m.linkLog m.linkEvents :=
  reached.lower.lower.elim (fun staged => ⟨_, m.base.linkClock.at_target staged.link⟩) fun ingress => ⟨_, ingress.link⟩

/-- On Ethernet the frame came under EtherType 0800, and the packet is what stands behind its header. -/
theorem PublicReached.ipv4_came (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) {packet : Slice U8} {cast} (came_ : .below (.Packet (.Ipv4 packet cast)) ∈ m.ipEvents) :
    ∃ frame, .below frame ∈ m.linkEvents ∧ _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) := by
  have up := StackJoinParts.handed_up_of_came reached.crossed.lower.linked (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
  obtain ⟨link, rel⟩ := reached.link_rel
  rw [m.base.linkRel, ethernet] at rel
  simp only [configuredLinkLogRelForMedium] at rel
  split at rel
  · exact rel.1.ipv4_up rel.1.bareIp_false up
  · exact rel.1.ipv4_up rel.1.bareIp_false up

/-- On bare IP the packet is the frame. -/
theorem PublicReached.bare_ipv4_came (reached : PublicReached p state m) (bare : m.base.medium = .Ip) {packet : Slice U8} {cast}
    (came_ : .below (.Packet (.Ipv4 packet cast)) ∈ m.ipEvents) :
    ∃ frame, .below frame ∈ m.linkEvents ∧ packet.val = frame.bytes.val := by
  have up := StackJoinParts.handed_up_of_came reached.crossed.lower.linked (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
  obtain ⟨link, rel⟩ := reached.link_rel
  rw [m.base.linkRel, bare] at rel
  exact rel.1.ipv4_up up

#print axioms PublicReached.ipv4_came
#print axioms PublicReached.bare_ipv4_came

end StackGlue.Poll
