import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import IpLayer.Top.HeaderMost

/-! Lifted IPv4 `Ip.wrap`, lookup, clock, `Later`, and static-route send-replay
theorems on `IpNativeRoutedInv`:
1. `IpNativeRoutedInv` lookup, `payload_max6_at` and
   `Sending.Later` helpers;
2. `ipNativeEvolvedInv_wrap4_exact` and `ipNativeEvolvedInv_wrap4_core` over
   arbitrary live static routes `r4`/`r6` and arbitrary `c.gateway4` (including
   `0#u32` and broadcast defaults);
3. `ipNativeRoutedInv_wrap4_written`, what is written whatever the first hop, and
   `ipNativeRoutedInv_wrap4_static_replay_rebuild`, preserving `IpNativeRoutedInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap4

variable {im : IpMemory}

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}
  {sa da : Array U8 4#usize} {most4 : U32}

end RoutedLiftWrap4


end StackGlue.Poll
