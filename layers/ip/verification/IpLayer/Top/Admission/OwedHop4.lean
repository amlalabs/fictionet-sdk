import IpLayer.Top.Admission.NextHop4
import IpLayer.Top.Routed.OrderedHop4

/-! # The next hop of a message the host owes over IPv4, with no Redirect in force

The rules send a message to a first hop of its own path. With no IPv4 entry among the routes learned, there is one:
the next hop the host reads from its addresses, its routes and its default router. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- **With no Redirect, a first hop of an IPv4 path is `IpAdmissionView.nextHop4`**, for a source the host holds or
takes in at this step. -/
theorem OrderedFirstHopWithStatic.nextHop4 {view : IpAdmissionView} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r6 : List routes.Route6} {address : TakenAddress} {source destination : U32} {tos : U8} {clock : U64}
    {paths : HostPaths} {hop : List UInt8}
    (first : OrderedFirstHopWithStatic (hostConfigTaking (hostOf view.config view.addresses4 e6 g4 g6) address)
      view.routes4 r6 paths clock.val ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop)
    (valid : RoutedPaths view.config none paths) (none_ : ∀ e ∈ paths.routes, e.key.ipv6 = true)
    (noRedirect : view.redirect4 = none) (from_ : view.SendsFrom4 address source destination) :
    ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val := by
  refine (nextHop4_firstHop_taking from_ ?_).mp ((orderedFirstHop4_iff valid.failed (by
    rw [addr4_natBytes]; exact selectRoute4_ordered view.routes4 destination clock)).mp first)
  rw [noRedirect]
  exact firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (r4 := view.routes4) valid nofun
    (.inr fun e member four => absurd (none_ e member) (by simp [four])) _ (fun nil => by rw [nil]; rfl) source
    destination tos hop

end IpLayerTop
