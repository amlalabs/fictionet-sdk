import StackProofs.Top.Glue.PollAnyIpTakes
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! How an IPv4 datagram stands to a host with `any_ip` on or off. With it on, only one
answer changes: a datagram the host would discard for its destination alone is its own when
it takes the destination in, unless it came as a link broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open scoped Classical in
/-- `v4::Host::addressed4` at either setting of `any_ip`. The addresses and groups are
valid ones, as `ConfigOk` says of the same settings with `any_ip` off. -/
theorem addressed4_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (reads : IpAdmissionReads mem host view)
    (valid : ConfigOk { view.config with any_ip := false } view.addresses4 e6 g4 g6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (source destination : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host source destination link = ok
      (if SrcBad4 view.addresses4 view.config.loopback source destination then .Not
       else if IsLocal4 view.addresses4 destination then final4F g4 destination .Ours link
       else if IsBcast4 view.addresses4 destination then .Broadcast
       else if IsGroup4 g4 destination then .Multicast
       else if view.takes4 destination = true ∧ link ≠ .Broadcast then .Ours
       else .Not) := by
  sorry

#print axioms addressed4_any_ip

end StackGlue.Poll
