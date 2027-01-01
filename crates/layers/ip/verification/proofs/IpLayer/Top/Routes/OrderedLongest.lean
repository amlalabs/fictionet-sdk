import IpLayer.Top.Routed.OrderedHop4

/-! # The first hop by the routes in their order is one the RFC's rule allows

The accepted texts ask for `OrderedFirstHopWithStatic`: of several IPv4 routes of the longest prefix, the one that stands
first. RFC 1812 5.2.4.3 asks for the longest prefix and leaves open which of those that are equally long
(`FirstHopWithStatic`). `OrderedFirstHopWithStatic.toFirstHopWithStatic` is why the accepted form asks for no less. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}

/-- An entry that stands by the routes in their order stands under a route of the longest prefix. -/
private theorem OrderedStandsAt.standsAt {e : RouteEntry} (stands : OrderedStandsAt cfg r4 r6 now e) :
    StandsAt cfg r4 r6 now e := by
  obtain ⟨sg4, sg6, router, stands⟩ := stands
  refine ⟨sg4, sg6, ?_, stands⟩
  split <;> rename_i family <;> simp only [family, ↓reduceIte] at router
  · exact router
  · exact router.toLongestPrefixRoute4

/-- Where no IPv4 route matches, the order of the routes decides nothing. -/
private theorem StandsAt.ordered {e : RouteEntry} (stands : StandsAt cfg r4 r6 now e)
    (none_ : e.key.ipv6 = false → OrderedRoute4Match r4 (addr4 e.key.destination) now none) :
    OrderedStandsAt cfg r4 r6 now e := by
  obtain ⟨sg4, sg6, router, stands⟩ := stands
  refine ⟨sg4, sg6, ?_, stands⟩
  split <;> rename_i family <;> simp only [family, ↓reduceIte] at router
  · exact router
  · cases sg4 with
    | none => exact none_ (by simpa using family)
    | some _ =>
      obtain ⟨_, member, live, _⟩ := router
      obtain ⟨row, held, rfl⟩ := List.mem_map.mp member
      exact absurd live (none_ (by simpa using family) row held)

/-- **A first hop by the routes in their order is a first hop by a route of the longest prefix.** -/
theorem OrderedFirstHopWithStatic.toFirstHopWithStatic {st : HostPaths} {k : PathKey} {hop : List UInt8}
    (first : OrderedFirstHopWithStatic cfg r4 r6 st now k hop) : FirstHopWithStatic cfg r4 r6 st now k hop := by
  have key {e} (found : st.route k = some e) : e.key = k := by simpa using List.find?_some found
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found stands usable legal => exact .cached e remote found stands.standsAt usable legal
  | static4 nh v4 remote noEntry matched legal =>
    exact .static4 nh.bv v4 remote (fun e found stands => noEntry e found
      ((orderedStandsAt_iff (by rw [key found, v4]) (by rw [key found]; exact matched)).mpr stands))
      matched.toLongestPrefixRoute4 legal
  | static6 nh v6 remote noEntry matched legal =>
    exact .static6 nh v6 remote (fun e found stands => noEntry e found (stands.ordered (by simp [key found, v6])))
      matched legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote (fun e found stands => noEntry e found (stands.ordered fun v4 => ?_)) ?_
      listed usable legal
    · rw [key found] at v4 ⊢
      simpa [v4] using noStatic
    cases v6 : k.ipv6 with
    | true => simpa [v6] using noStatic
    | false =>
      simp only [v6, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      exact noStatic.toLongestPrefixRoute4

#print axioms OrderedFirstHopWithStatic.toFirstHopWithStatic

end IpLayerTop
