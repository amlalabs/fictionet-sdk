import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import UdpLayer.Top.Form.Configured

/-! The settings one sync gives UDP: the stack's sources, addresses and sizes. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Source and address fields that the native synchronization installs.
The receive capacity and other fixed UDP settings come from the live relation. -/
def nativeUdpSourceTarget {R MB : Usize} (st : stackOn! lm R MB) (live : Cfg) : Cfg :=
  let addresses := addressListsOf st.addresses
  { live with
    s4 := UdpEffect.source4Of st.sources.1 addresses
    s6 := st.sources.2
    addrs := addresses }

/-- The native writeback supplies the new address validity, and the old relation
supplies the unchanged receive capacity. -/
theorem StackUdpSourcesValid.targetCfgOk
    {R MB : Usize} {st : stackOn! lm R MB} (valid : StackUdpSourcesValid st)
    {live : Cfg} (capacity : Udp.Host.minReceiveBuffer false ≤ live.cap) :
    CfgOk (nativeUdpSourceTarget st live) := by
  have primary := (valid.toCfgOk live.cap live.slotCount live.ephemeralKey live.boot capacity).1
  unfold nativeUdpSourceTarget
  dsimp only
  rw [primary]
  exact ⟨capacity, valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group⟩

#print axioms StackUdpSourcesValid.targetCfgOk

end StackGlue.Poll
