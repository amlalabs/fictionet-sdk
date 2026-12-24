import IpLayer.Top.Error4.EndReply
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollEntryIpNativeRouted

/-! # The first hop of a frame about an IPv4 datagram, by the rules of the ordered table

The native host finds the router of a destination in its table and then the next hop. The rules of
the ordered table give the same first hop, from an address the host holds or only takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
  {q : Whole.State}

/-- The reading of the host's memory is the one IP's own theorems use. -/
private theorem ipAdmissionView_eq (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    ipAdmissionView s.host = hostView c e4 e6 r4 r6 s.host := by
  obtain ⟨_, config, addresses4, routes4⟩ := inv.reading
  obtain ⟨addresses, read, _, addresses6⟩ := inv.addr6
  obtain rfl := Library.ok_inj read
  exact IpAdmissionView.mk.injEq .. ▸
    ⟨config, addresses4, by simpa using addresses6, routes4, inv.routes6Take, rfl, rfl⟩

/-- The native next hop to the source of the IPv4 datagram `p`, from an address the host holds or
takes in for `p`, is the first hop the rules of the ordered table give. -/
theorem hostTaking4_orderedFirstHop (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {p : List UInt8} {from_ to_ : U32} {tos : U8}
    {hop : List UInt8} (asked : to_ = wireSource4 p)
    (own : (hostTaking4 c e4 e6 g4 g6 s.host p).local4 (natBytes 4 from_.val) = true) :
    OrderedFirstHopWithStatic (hostTaking4 c e4 e6 g4 g6 s.host p) r4 r6 q.paths s.host.now.val
      ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, tos.val⟩ hop ↔
    ∃ next, (ipAdmissionView s.host).nextHop4 s.host.now from_ to_ tos = some next ∧ hop = natBytes 4 next.val := by
  subst asked
  unfold hostTaking4 takenFor4 at own ⊢
  rw [ipAdmissionView_eq inv] at own ⊢
  exact (orderedFirstHop4_iff inv.paths.failed (by rw [addr4_natBytes]; exact selectRoute4_ordered r4 _ _)).trans
    (inv.routed.first_hop4 noStale ((IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 s.host) e6 g4 g6 _ _ _).mp own))

#print axioms hostTaking4_orderedFirstHop

end StackGlue.Poll
