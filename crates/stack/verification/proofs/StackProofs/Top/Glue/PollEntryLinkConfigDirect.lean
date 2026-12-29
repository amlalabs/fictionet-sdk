import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Top.Form.Ethernet.Rel

/-! # Direct Link configuration calls at the Link's own clock -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-! ## Unchanged-clock direct Link commands, clock alignment, and `LinkRoutesStep` -/

/-- Direct Link configuration commands executed at the unchanged native Link clock
(`link.now`). -/
inductive DirectLinkConfigCall where
  | address4 (request : fictionet_interface_packets.Address4Request)
  | setIpv4Broadcasts (broadcasts : Slice U32)
  | request6 (request : fictionet_interface_packets.AddressRequest)

/-- Execute one direct Link configuration command at the unchanged native Link clock. -/
def applyDirectLinkConfig (link : lm.State) :
    DirectLinkConfigCall → Result lm.State
  | .address4 rq => Link.address4 lm.mem link rq
  | .setIpv4Broadcasts bs => Link.set_ipv4_broadcasts lm.mem link bs
  | .request6 rq => discovery.Link.request lm.mem link link.now rq

/-- Exact discharge of `PollEntryRoutesSpec.LinkRoutesStep` for `applyDirectLinkConfig`
and `LinkConfigRel c₀`: every unchanged-clock direct Link configuration step appends
only silent direct events to `g₁` and leaves Link-to-IP history `h₁` verbatim. -/
theorem directLinkConfig_linkRoutesStep (c₀ : _root_.Link.Calls.Config) :
    LinkRoutesStep applyDirectLinkConfig (LinkConfigRel c₀) := by
  intro link g₁ h₁ dc hrel
  cases dc with
  | address4 rq =>
    obtain ⟨link', hrun, hrel'⟩ := LinkConfigRel.address4_step hrel rq
    exact ⟨link', [.directAddress4 (readAddress4Request rq)], hrun, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨link', hrun, hrel'⟩ := LinkConfigRel.set_ipv4_broadcasts_step hrel bs
    exact ⟨link',
      [.directSetIpv4Broadcasts ((bs.val.take (min link.broadcasts_capacity.val 4)).map bytes4)],
      hrun, hrel'⟩
  | request6 rq =>
    obtain ⟨link', own', reports, cs, hrun, _, hrel'⟩ := LinkConfigRel.request6_step hrel rq
    exact ⟨link',
      (LinkLayerProgress.startEvents cs.state.nd link.now.val).map LinkConfigEv.normal ++
        [.directRequest6 link.now.val (readAddressRequest rq) own' reports],
      hrun, by simpa [List.append_assoc] using hrel'⟩

end StackGlue.Poll
