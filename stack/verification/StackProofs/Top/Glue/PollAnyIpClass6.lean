import StackProofs.Top.Glue.PollAnyIpTakes
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Arrive

/-! Whether an IPv6 packet is for a host with `any_ip` on or off: one of its addresses, one
of its groups, or an address it takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `v6::Host::for_us6` at either setting of `any_ip`. -/
theorem for_us6_any_ip {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {view : IpAdmissionView}
    (reads : IpAdmissionReads (StackEffect.Tx.ipMem R MB) s.host view)
    (groupsLen : s.host.groups6_len.val ≤ 8)
    (groups : s.host.groups6.val.take s.host.groups6_len.val = g6)
    (multicast : ∀ g ∈ g6, g.val / 2 ^ 120 = 255) (destination : U128) :
    v6.Host.for_us6 (StackEffect.Tx.ipMem R MB) s.host destination = ok
      ((hostOf c e4 view.addresses6 g4 g6).own6 (natBytes 16 destination.val) ||
        (hostOf c e4 view.addresses6 g4 g6).groups6 (natBytes 16 destination.val) ||
        view.takes6 destination) := by
  sorry

#print axioms for_us6_any_ip

end StackGlue.Poll
