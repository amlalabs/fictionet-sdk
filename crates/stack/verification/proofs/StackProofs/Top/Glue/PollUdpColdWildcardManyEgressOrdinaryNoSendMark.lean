import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark

/-! # Frame: the first ordinary packet of one row starts to wait for an IPv6 lookup

Row `i` stores the lookup, and its first ordinary packet is waiting for it in the
run. Every queue stays, and so does every tracked wildcard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinaryMark

/-- `packet` waiting for the lookup `hop`. -/
abbrev udpPacketWaiting (packet : Udp.Host.PendingSend) (hop : U128) : Udp.Host.PendingSend :=
  { packet with resolution := .waiting hop.val }

end ColdWildcardOrdinaryMark

end StackGlue.Poll
