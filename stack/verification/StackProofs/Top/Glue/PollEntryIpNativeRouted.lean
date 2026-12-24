import IpLayer.Top.Routed.Unreachable
import StackProofs.Top.Driven.Rel
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv

/-! # The stack's IP invariant and IP's own

`IpNativeEvolvedInv` is IP's `RoutedInv` on the stack's memory, with the IPv6 addresses held the first of those
assigned. So what IP proves of a host with static routes is read here with `routed` and `of_routed`. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB} {q : Whole.State}

theorem IpNativeEvolvedInv.routed (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv (ipMem R MB) c e4 e6 r4 r6 g4 g6 s q :=
  { inv with
    routeCache := { inv.routeCache with }
    routes4Take := ⟨s.host.routes4.to_slice, rfl, by simpa using inv.routes4Len, by simpa [liveRoutes4] using inv.routes4Take⟩
    routes6Take := ⟨s.host.routes6.to_slice, rfl, by simpa using inv.routes6Len, by simpa [liveRoutes6] using inv.routes6Take⟩
    six := { inv.six with } }

theorem IpNativeEvolvedInv.of_routed (inv : RoutedInv (ipMem R MB) c e4 e6 r4 r6 g4 g6 s q)
    (held : q.six.held = q.six.assigned.take (min 4 s.host.address_limits.2.val)) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q := by
  obtain ⟨rows4, read4, len4, take4⟩ := inv.routes4Take
  obtain ⟨rows6, read6, len6, take6⟩ := inv.routes6Take
  obtain rfl : s.host.routes4.to_slice = rows4 := Library.ok_inj read4
  obtain rfl : s.host.routes6.to_slice = rows6 := Library.ok_inj read6
  exact { inv with
    routeCache := { inv.routeCache with }
    routes4Len := by simpa using len4
    routes4Take := by simpa [liveRoutes4] using take4
    routes6Len := by simpa using len6
    routes6Take := by simpa [liveRoutes6] using take6
    six := { inv.six with held_assigned := held } }

/-- The stack's IP takes the notice of an unreachable next hop, as IP proves it (`RoutedInv.arrive_unreachable`). -/
theorem IpNativeEvolvedInv.arrive_unreachable (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    ∃ s', (StackDriven.Prepare.ipTakes R MB).arrive s now (.Unreachable notice) = ok (.Done, s') ∧
      s'.host = { s.host with
        icmp := s'.host.icmp, redirect4_set := IpLayerDropTo.holdsPast s.host notice.next_hop } ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' (IpLayerDropTo.hopLost notice.next_hop q) := by
  obtain ⟨s', run, host, left⟩ := inv.routed.arrive_unreachable now notice
  exact ⟨s', run, host, .of_routed left (by rw [host]; exact inv.six.held_assigned)⟩

end StackGlue.Poll
