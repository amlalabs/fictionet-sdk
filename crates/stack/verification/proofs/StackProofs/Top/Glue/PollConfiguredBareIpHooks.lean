import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import LinkLayer.Top.Form.BareIp.Rel

/-! Scheduled transport hooks for bare IP at the configured device MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls Machines.Storage
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {deviceMtu : U32}

/-- The evolving bare-IP Link configuration supplies the two concrete MTUs
used by the local transport hooks at the constructor's device MTU. -/
theorem _root_.LinkLayerForm.BareIpConfigRel.configured_link_mtus {linkCfg : _root_.Link.Calls.Config}
    {link : lm.State} {log : List LinkConfigEv} {history : List PollLinkEv}
    (mtu : linkCfg.deviceMtu = deviceMtu.val)
    {ahead : Prop} (rel : BareIpLogRel ahead linkCfg link log history) :
    link.medium = .Ip ∧ link.device_mtu = deviceMtu ∧ link.nd.link_mtu = deviceMtu := by
  obtain ⟨medium, device, _, v6, _⟩ := rel.outgoing_mtus
  have nativeMtu : link.device_mtu = deviceMtu := UScalar.eq_of_val_eq (device.trans mtu)
  exact ⟨medium, nativeMtu, v6.trans nativeMtu⟩

#print axioms BareIpConfigRel.configured_link_mtus

end StackGlue.Poll
