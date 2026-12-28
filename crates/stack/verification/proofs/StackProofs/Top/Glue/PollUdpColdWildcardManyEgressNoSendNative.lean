import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import IpLayer.Top.Pads
import LinkLayer.Effect.Discovery.Resolving

/-! # The native calls of a `udp_step` that sent nothing

`udp_step_no_send_of_run` inverts every successful `InterfaceOf.udp_step` whose
result is not `.Sent`, on bare IP and on Ethernet. `UdpNoSendCalls` lists the UDP
calls it made, in order. `UdpRetryOps` and `UdpFullOps` hold the IP, Link and
device side. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {UM U P Rows Addr : Type}

abbrev udpWaitingV6 (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem

/-- A ready IPv4 header names an IPv4 next hop. -/
theorem ip_ready_v4_next_hop {ip next : StackDriven.IpState R MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {header : layer.Header (fictionet_interface_packets.Frame U32)} {destination : Std.Array U8 4#usize}
    (family : request.destination = .V4 destination)
    (ready : (StackDriven.Prepare.ipLayer R MB).header ip request = ok (.Now header, next)) :
    ∃ octets, header.requested.next_hop = .V4 octets :=
  IpLayerPads.ipv4_header_hop (StackEffect.Tx.ipMem R MB) ip next request header family ready

end StackGlue.Poll
