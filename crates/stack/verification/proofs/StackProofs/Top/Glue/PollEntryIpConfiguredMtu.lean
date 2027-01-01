import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollEntryIpConfiguredInv

/-! The native configuration writes preserve the IP MTU and the payload
bounds used by bare-IP egress. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerSend FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

structure IpEgressMtu (mtu : Usize) (ip : StackDriven.IpState im) : Prop where
  device : ip.host.config.mtu = mtu
  ipv6 : IpLayerPmtu.hostMtu6 ip.host ≤ mtu.val
  payload : IpPayloadFitsMtu ip

end StackGlue.Poll
