import FictionetStack
import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Inv.Sim

/-! # Pre-poll UDP send obstructions and family-zero placeholder `prepare`/`emit` correspondence -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop UdpLayerSim UdpLayerRfc
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section PrePollUdpSendObstructionsAndPlaceholder

/-- Pseudo-header IP addresses for an emitted IPv4 UDP datagram. -/
def emittedUdpIpv4Addrs (src dst : Array U8 4#usize) : Udp.IpAddrs :=
  .v4 (octs src.val) (octs dst.val) (by rw [octs_length]; exact src.property)
    (by rw [octs_length]; exact dst.property)

/-- Pseudo-header IP addresses for an emitted IPv6 UDP datagram. -/
def emittedUdpIpv6Addrs (src dst : Array U8 16#usize) : Udp.IpAddrs :=
  .v6 (octs src.val) (octs dst.val) (by rw [octs_length]; exact src.property)
    (by rw [octs_length]; exact dst.property)

end PrePollUdpSendObstructionsAndPlaceholder

end StackGlue.Poll
