import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import UdpLayer.Top.Form.Configured

/-! The settings one sync gives UDP: the stack's sources, addresses and sizes. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Source and address fields that the native synchronization installs.
The receive capacity and other fixed UDP settings come from the live relation. -/
def nativeUdpSourceTarget {R MB : Usize} (st : Stack R MB) (live : Cfg) : Cfg :=
  let addresses := addressListsOf st.addresses
  { live with
    s4 := UdpEffect.source4Of st.sources.1 addresses
    s6 := st.sources.2
    addrs := addresses }

/-- UDP's live configuration once the sync has stored the stack's sizes, before the sources change. -/
abbrev udpSizedLive {R MB : Usize} (c : Cfg) (live : Option UdpLiveCfg) (st : Stack R MB) : UdpLiveCfg :=
  (UdpLiveCfg.ofCfg (cfgWithLive c live)).withSizes st.sizes.1 st.sizes.2

/-- The configured run once the sync has written the stack's sizes: only the live settings change. -/
abbrev udpSizedRun {R MB : Usize} (c : Cfg) (q : RunWithConfig) (st : Stack R MB) : RunWithConfig :=
  { q with live := some (udpSizedLive c q.live st) }

/-- The native writeback supplies the new address validity, and the old relation
supplies the unchanged receive capacity. -/
theorem StackUdpSourcesValid.targetCfgOk
    {R MB : Usize} {st : Stack R MB} (valid : StackUdpSourcesValid st)
    {live : Cfg} (capacity : Udp.Host.minReceiveBuffer false ≤ live.cap) :
    CfgOk (nativeUdpSourceTarget st live) := by
  have primary := (valid.toCfgOk live.cap live.slotCount live.ephemeralKey live.boot capacity).1
  unfold nativeUdpSourceTarget
  dsimp only
  rw [primary]
  exact ⟨capacity, valid.s4_not_group, valid.s6_not_group, valid.addrs4, valid.addrs6_not_group⟩

/-- What UDP is set to after a sync that read the address lists `addresses`. -/
abbrev udpSyncedLive {R MB : Usize} (st : Stack R MB) (addresses : UdpEffect.AddressLists) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 addresses, s6 := st.sources.2, addrs := addresses
    z4 := st.sizes.1, z6 := st.sizes.2 }

#print axioms StackUdpSourcesValid.targetCfgOk

end StackGlue.Poll
