import IpLayer.Top.Error4.Send
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Key
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Error4.TimeExceeded

/-! # The next hop of an IPv4 message at the host's time -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareV4Send

variable {im : IpMemory}

/-- `Host.next_hop4_for` gives the address of the router `Host.next_hop4_for_at` finds at the host's time. -/
theorem next_hop4_for_of_at {s : StackDriven.IpState im} {from_ to_ : U32} {tos : U8} {hop : Option U32}
    (run : Host.next_hop4_for_at (ipMem im) s.host from_ to_ tos s.host.now = ok hop) :
    Host.next_hop4_for (ipMem im) s.host from_ to_ tos =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) := by
  unfold Host.next_hop4_for; rw [run, bind_ok]
  cases hop with
  | none => rfl
  | some nh => simp only [Option.map_some, (addrOf_v4 nh).1, bind_ok]

end NativePrepareV4Send

end StackGlue.Poll
