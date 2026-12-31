import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import UdpLayer.Top.Form.Configured

/-! The settings one sync gives UDP: the stack's sources, addresses and sizes. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Source and address fields that the native synchronization installs. The other settings stay. -/
def nativeUdpSourceTarget {im : IpMemory} (st : stackOn! lm im) (live : Cfg) : Cfg :=
  let addresses := addressListsOf st.addresses
  { live with
    s4 := UdpEffect.source4Of st.sources.1 addresses
    s6 := st.sources.2
    addrs := addresses }

/-- They are settings UDP can have. -/
theorem StackUdpSourcesValid.targetCfgOk
    {im : IpMemory} {st : stackOn! lm im} (valid : StackUdpSourcesValid st)
    {live : Cfg} : CfgOk (nativeUdpSourceTarget st live) := by
  unfold nativeUdpSourceTarget
  dsimp only
  rw [valid.source4_eq]
  exact ⟨valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group⟩

#print axioms StackUdpSourcesValid.targetCfgOk

end StackGlue.Poll
