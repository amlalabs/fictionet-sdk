import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # A refused cold wildcard send leaves the queue

From `.prepared resolvedAddr`, native `Udp.unsent` pops the datagram into `.pendingUnsentRefusal why`
(`coldWildcardAdmission_unsent_to_pending`). Native `Udp.pull` then drains `send_error`, hands up
`.IpResult (some occ.slot) (.Refused why)`, and the state is in `RetainedUdpSyncRel` again
(`coldWildcardAdmission_drain_unsent_enters_retained`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardElim

/-- Pseudo-header IP addresses for an emitted cold wildcard datagram at its
reached nonzero source `s4`/`s6`. -/
def coldWildcardEmittedAddrs (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128)
    (rem : addresses.Address) : Udp.IpAddrs :=
  match fam, rem with
  | .v4, .V4 dst => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) dst
  | .v6, .V6 dst => emittedUdpIpv6Addrs (core.num.U128.to_be_bytes s6) dst
  | _, _ => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) (Array.repeat 4#usize 0#u8)

end ColdWildcardElim

end StackGlue.Poll
