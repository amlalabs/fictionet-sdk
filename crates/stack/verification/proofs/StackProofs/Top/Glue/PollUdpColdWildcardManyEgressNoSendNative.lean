import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import IpLayer.Top.Pads
import LinkLayer.Effect.Discovery.Resolving

/-! # The next hop of an IPv4 datagram that IP takes is an IPv4 one -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}
variable {UM U P Rows Addr : Type}

/-- A ready IPv4 header names an IPv4 next hop. -/
theorem ip_ready_v4_next_hop {ip next : StackDriven.IpState im}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {header : layer.Header (fictionet_interface_packets.Frame U32)} {destination : Std.Array U8 4#usize}
    (family : request.destination = .V4 destination)
    (ready : (StackDriven.Prepare.ipLayer im).header ip request = ok (.Now header, next)) :
    ∃ octets, header.requested.next_hop = .V4 octets :=
  IpLayerPads.ipv4_header_hop (StackEffect.Tx.ipMem im) ip next request header family ready

end StackGlue.Poll
