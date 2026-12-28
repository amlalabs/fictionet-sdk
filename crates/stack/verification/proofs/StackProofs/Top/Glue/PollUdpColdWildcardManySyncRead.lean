import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollUdpRetainedBundleState
import StackProofs.Top.Glue.PollUdpSyncSettings

/-! # One native `InterfaceOf.sync_sockets_slow`, read off the UDP table

The sources, the addresses and the size limits are written, every queued source is
checked, and the deferral marks are cleared. Nothing leaves a queue, no wait
changes, and a report owed stays owed. This reads no model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The UDP configuration a sync from this stack leaves current. -/
def udpSyncLive {R MB : Usize} (st : Stack R MB) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses), s6 := st.sources.2
    addrs := addressListsOf st.addresses, z4 := st.sizes.1, z6 := st.sizes.2 }

variable {R MB : Usize}

end StackGlue.Poll
