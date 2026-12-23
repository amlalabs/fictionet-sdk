import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Top.Form.BareIp.Rel

/-! # The stack's route calls on a bare IP link

`bareIpConfig_linkRoutesStep`: each keeps `BareIpConfigRel`, at any clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- Literal, unguarded `LinkRoutesStep applyLinkRoutesCall (BareIpConfigRel c₀)`
across all three `LinkRoutesCall` arms and arbitrary `now : U64`. -/
theorem bareIpConfig_linkRoutesStep (c₀ : _root_.Link.Calls.Config) :
    LinkRoutesStep applyLinkRoutesCall (BareIpConfigRel c₀) := by
  intro link g₁ h₁ lc hrel
  cases lc with
  | address4 rq =>
    obtain ⟨link', hrun, hrel', _⟩ := hrel.address4_step rq
    exact ⟨link', [.directAddress4 (readAddress4Request rq)], hrun, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨link', hrun, hrel', _⟩ := hrel.set_ipv4_broadcasts_step bs
    exact ⟨link',
      [.directSetIpv4Broadcasts ((bs.val.take (min link.broadcasts_capacity.val 4)).map bytes4)],
      hrun, hrel'⟩
  | request6 now rq =>
    obtain ⟨link', own', reports, hrun, hrel', _⟩ := hrel.request6_step now rq
    exact ⟨link', [.directRequest6 link.now.val (readAddressRequest rq) own' reports], hrun, hrel'⟩

end StackGlue.Poll
