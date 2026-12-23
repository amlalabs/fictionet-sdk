import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollConfiguredBareIpHooks

open Aeneas Std
open fictionet_layer_link
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The constructor-selected Link model fixes the medium and its native MTUs.
An IP relation that preserves the same device MTU supplies the common bare-IP
bounds, while the Link model supplies Ethernet coherence. -/
theorem configuredLink_ip_admission_at_device_mtu
    {R MB : Usize} {E : Type}
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : Medium}
    {linkRel : StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop}
    {ipRel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
    (linkMtu : cfg.deviceMtu = deviceMtu.val)
    (linkModel : linkRel = configuredLinkRelForMedium cfg deviceMtu medium)
    (ipMtu : ∀ {ip log history}, ipRel ip log history → ip.host.config.mtu.val = deviceMtu.val) :
    (∀ {before after log₁ hist₁ log₂ hist₂},
      linkRel before log₁ hist₁ → linkRel after log₂ hist₂ → after.medium = before.medium) ∧
    (∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip → linkRel link l₁ h₁ → ipRel ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val) ∧
    (∀ {link log history}, link.medium = .Ethernet → linkRel link log history →
      LinkLayerArp.LinkCoherent link) := by
  subst linkRel
  refine ⟨?_, ?_, ?_⟩
  · intro before after log₁ hist₁ log₂ hist₂ beforeRel afterRel
    exact (configuredLinkRelForMedium_media afterRel).1.trans
      (configuredLinkRelForMedium_media beforeRel).1.symm
  · intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
    have mediumIp : medium = .Ip := (configuredLinkRelForMedium_media linkLive).1.symm.trans bare
    rw [mediumIp] at linkLive
    obtain ⟨_, device, nd⟩ := BareIpConfigRel.configured_link_mtus linkMtu linkLive.1
    rw [device, nd, ipMtu ipLive]
    exact ⟨rfl, rfl⟩
  · intro link log history ethernet live
    exact (configuredLinkRelForMedium_media live).2 ethernet

#print axioms configuredLink_ip_admission_at_device_mtu

end StackGlue.Poll
